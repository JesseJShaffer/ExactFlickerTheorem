"""Evidence for factorial-period block estimates with physical prime-power capacities."""
from fractions import Fraction as F
from functools import lru_cache
from math import gcd,lcm
import argparse,json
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

def run(J,ratios,base_k,iterations,mode="bt"):
    bs=load_banks()
    if not base_k:bs.pop(223092870)
    tab={k:core.table(bank,J) for k,bank in bs.items()}
    base=core.baseline()
    prefix=physical_grid(None,J,base,mode)
    lo=TICK;hi=6*TICK//5;history=[[lo,hi]]
    choices=list(bs)
    for _ in range(iterations):
        rows=core.bounds_for_cells(prefix,lo,hi)
        opts=[extremize(bs,tab,rows,None,None,b)[:2] for b in choices]
        lo=max([lo]+[p[0] for p in opts]);hi=min([hi]+[p[1] for p in opts])
        if [lo,hi]==history[-1]:break
        history.append([lo,hi])
    eta=source_penalty()
    output=[]
    pairs=[(k,k) for k in bs]
    pairs.extend((a,b) for a in choices[-3:] for b in choices[-3:] if a!=b)
    for v in ratios:
        c=F(v,1000)
        cells=physical_grid(c*c,J,base,mode)
        rows=core.bounds_for_cells(cells,lo,hi)
        lb=int((lo*c*c-hi).__floor__());ub=int((hi*c*c-lo).__ceil__())
        lw=uw='prefix'
        trials={}
        for a,b in pairs:
            l,u,p,q,den=extremize(bs,tab,rows,c*c,a,b)
            trials[f'{a}/{b}']=[l,u]
            if l>lb:lb,lw=l,[a,b]
            if u<ub:ub,uw=u,[a,b]
        net=(lb-eta*ub).__floor__()
        output.append(dict(ratio=str(c),lower=lb,upper=ub,lower_banks=lw,upper_banks=uw,net_lower=net,trials=trials))
        print(J,v,lb,ub,net,lw,uw,flush=True)
    return dict(J=J,denominator=TICK,species_penalty=str(eta),prefix_history=history,ratios=output,
                cap=mode,
                verification='Explicit first-difference Abel-price checks at every step for both sides.')

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--slots',type=int,default=6720)
    parser.add_argument('--ratios',default='1010,1012,1015,1020,1025,1029,1030')
    parser.add_argument('--without-23',action='store_true')
    parser.add_argument('--cap',choices=['bt','binomial'],default='bt')
    parser.add_argument('--iterations',type=int,default=24)
    parser.add_argument('--output',required=True,type=Path)
    args=parser.parse_args()
    data=run(args.slots,list(map(int,args.ratios.split(','))),not args.without_23,args.iterations,args.cap)
    args.output.write_text(json.dumps(data,indent=2)+'\n')
