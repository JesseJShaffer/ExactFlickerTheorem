"""Arithmetic receiver functions reproduced from the v2 research package."""
import json
from fractions import Fraction as F
from math import lcm
from pathlib import Path
import coupled_crest_sweep as core
from check_block_prices import construct_prices, check_prices
from crest_schur import log_bounds_at_most_two
HERE=Path(__file__).resolve().parent
TICK=core.TICK


def source_penalty():
    # Bounds in BlockEstimate.md: 2 distinct triprime debits plus the sorted quadruple debit.
    v=F(1,3)
    weighted=integral=F(0)
    power=v
    for j in range(1,29):
        power*=v
        if j%2: weighted+=F(2,j)
        integral+=weighted*power/(j+1)
    Iupper=integral+2*power*v/(1-v)
    hL,hU=log_bounds_at_most_two(F(4,3))
    Jupper=(12*hU*hU-20*hL**3)/42
    eta=(10**6*(2*Iupper+Jupper)).__ceil__()
    assert eta<=306750
    return F(eta,10**6)


def load_banks():
    bs=json.loads((HERE/'crest_schur_results.json').read_text())['banks']
    bs.append(json.loads((HERE/'crest23.json').read_text()))
    base=core.baseline()
    bs.insert(0,dict(period=30,denominator=1,numerators={1:1,2:-1,3:-1,5:-1,30:1},
                     min_height=[0,1],max_height=[1,1],drift_floor_ceil_trillionths=[
                         (base[0]*10**12).__floor__(),(base[1]*10**12).__ceil__()]))
    return {b['period']:b for b in bs}


def physical_grid(lam,J,base,mode="bt"):
    H=[F(1)] if lam is None else [F(1),lam]
    cuts=sorted({F(0)}|{s/j for s in H for j in range(1,J+2)})
    cells=[]
    for left,right in zip(cuts,cuts[1:]):
        mid=(left+right)/2
        # Montgomery--Vaughan, q=1, at fixed positive cell width then x -> infinity.
        cap=(2*(right-left)*TICK/base[0]).__ceil__() if mode=="bt" else core.entropy_cap(left,right,base[0])
        cells.append((right,cap,1//mid,lam//mid if lam is not None else None))
    return cells


def extremize(bs,tab,rows,lam,left,right):
    base=core.baseline()
    B=bs[right]; bd=B['denominator']; lo_b,hi_b=tuple(F(i,10**12) for i in B['drift_floor_ceil_trillionths'])
    if left is None:
        den=bd; multB=1; low_c=lo_b;hi_c=hi_b
    else:
        A=bs[left]; ad=A['denominator']; den=lcm(ad,bd);multB=den//bd;multA=den//ad
        lo_a,hi_a=tuple(F(i,10**12) for i in A['drift_floor_ceil_trillionths'])
        low_c=lam*lo_b-hi_a;hi_c=lam*hi_b-lo_a
    low_c=low_c*TICK/(base[1] if low_c>=0 else base[0])
    hi_c=hi_c*TICK/(base[0] if hi_c>=0 else base[1])
    wl=[];wu=[]
    for _,cap,j,t,_,_ in rows:
        if left is None:
            h,k=core.interval(tab[right],j)
        else:
            bmin,bmax=core.interval(tab[right],t)
            amin,amax=core.interval(tab[left],j)
            h=multB*bmin-multA*amax;k=multB*bmax-multA*amin
        wl.append(h);wu.append(-k)
    p=construct_prices(rows,wl);m=check_prices(rows,wl,p)
    q=construct_prices(rows,wu);n=check_prices(rows,wu,q)
    return (low_c+F(m,den)).__floor__(),(hi_c-F(n,den)).__ceil__(),p,q,den
