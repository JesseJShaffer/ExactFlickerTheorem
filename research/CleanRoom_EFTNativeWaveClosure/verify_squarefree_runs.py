#!/usr/bin/env python3
"""Full-pair clock comparison, followed by non-enumerative primorial block bounds."""
from math import prod
from pathlib import Path
from collections import Counter
import json

from probe_native_wave_turnover import profile, exact_species
from verify_all_lane_cofactor_capacity import source_bank, prefix_waves
from verify_newton_prefix_transfer import grid
from verify_near_source_phase import root_floor


HERE=Path(__file__).resolve().parent


def numeric(W,q,t,k,units,stats):
    # Independent integer square clocks through the greatest address.
    L=W*t
    U=L+2*k*W
    assert W*W<=L and U<=(q*W)*(q*W) and 2*k<=q
    failures=[set() for j in range(k)]
    arms=[set() for j in range(2*k)]
    for p in source_bank(root_floor(U-1,2)):
        if p<q:
            continue
        d=p*p
        for u in range((L-1)//d+1,(U-1)//d+1):
            x=d*u
            i,r=divmod(x-L,W)
            if r not in units:
                continue
            assert grid(x,W,d)==[t+i,r,u,0]
            failures[i//2].add(r)
            arms[i].add(r)
    bad=set.union(*failures)
    assert bad==set.union(*arms) and len(bad)<=sum(map(len,failures))
    assert all(failures[j]==arms[2*j]|arms[2*j+1] for j in range(k))
    clean=units-bad
    assert clean
    samples=[]
    if W<=210:
        bank=source_bank(root_floor(U-1,2))
        for r in sorted(units):
            support=set()
            runs=[]
            good=True
            for i in range(2*k):
                x=L+W*i+r
                f=profile(x,bank)
                assert not (set(dict(f))&support)
                support.update(dict(f))
                good=good and all(e==1 for p,e in f)
                runs.append(dict(x=x,profile=f,species=exact_species(f),label=f[0][0],
                                 grid=grid(x,W,f[0][0])))
                stats['full_profiles']+=1
            assert good==(r in clean)
            if good and not samples:
                samples=runs
    stats.update(physical_runs=1,lanes=len(units),through=len(clean))
    return dict(W=W,t=t,q=q,k=k,miss_per_pair=list(map(len,failures)),
                missed=len(bad),retained=len(clean),witness=samples)


def algebra(W,P,q,k,stats):
    D=P//(4*k)
    assert 48*k*k<=q-1 and P>=q*q*q*q*q and W*W<=3*(q-1)*P*P
    assert 4*k*D<=P<4*k*(D+1)
    assert 4*k*W<=(q-1)*P
    assert 384*k*k*k<=q*q
    top=(q*W)*(q*W)
    upper=top//((D+1)*(D+1))
    assert 8*k*upper<=P
    numerator=(q-1)*D+2*W+2*(q-1)*upper
    assert k*numerator<=(q-1)*P
    stats['directed_budgets']+=1
    # An exact phase control for a pair ending at the promoted square.
    # This read tests the source clock. It makes no primality inference.
    t=q*q*W-2*k
    r=1
    v=grid(t*W+r,W,q*q)
    assert v[0]==t and v[1]==r and t+2*k==q*q*W
    return dict(k=k,head=q,width=W,units=P,D=D,upper_charge=upper,
                guaranteed=P-k*numerator//(2*(q-1)),origin=t,mark=q*q,grid=v)


def main():
    stats=Counter()
    physical=[]
    budgets=[]
    P=W=1
    primorial=prefix_waves()
    primes=source_bank(1800)
    for n,p in enumerate(primes[:-1]):
        W*=p
        P*=p-1
        q=primes[n+1]
        assert q<=1<<(n+4) and 2*n+1<=p
        if n>=64:
            assert (1<<(5*(n+4)))<=(1<<n)*prod(range(1,n+1))<=P
            stats['factorial_cases']+=1
            limit=root_floor((q-1)//48,2)
            for k in range(1,limit+1):
                row=algebra(W,P,q,k,stats)
                if n in (64,96,128,200,260) and k==limit:
                    budgets.append(row)
            assert 48*(limit+1)*(limit+1)>q-1
        if 6<=W<=30030:
            units=set(primorial[W])
            for k in sorted({1,2,(q-1)//2}):
                for t in (W, q*W, q*q*W-2*k):
                    physical.append(numeric(W,q,t,k,units,stats))
    packet=dict(all_checks_ok=True,native_operator_receipts=stats,budgets=budgets,physical=physical)
    (HERE/'squarefree_runs_receipt.json').write_text(json.dumps(packet,indent=2,sort_keys=True)+'\n')
    print(stats)


if __name__=='__main__':
    main()
