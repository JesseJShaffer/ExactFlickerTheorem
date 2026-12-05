"""Construct rational prices and independently evaluate the Abel inequality.

This verifies each tightening of the 6,720-slot prefix enclosure and the
1.018 paired-step bound, with the price vector as the only witness to each bound.
Use python check_block_prices.py. Requires the adjacent JSON receipts.
"""
from bisect import insort
from fractions import Fraction as F
from pathlib import Path
import hashlib
import json
import coupled_crest_sweep as core

HERE=Path(__file__).resolve().parent

def construct_prices(rows,weights):
    slopes=[]
    left=right=0
    cuts=[]
    for (_,cap,_,_,lo,hi),w in zip(rows,weights):
        size=hi-left if cap is None else min(cap,hi-left)
        if size:
            insort(slopes,(w,size))
            right+=size
        cut_left=cut_right=None
        while left<lo:
            v,k=slopes.pop(0)
            take=min(k,lo-left)
            left+=take
            cut_left=v
            if take<k:
                slopes.insert(0,(v,k-take))
        while right>hi:
            v,k=slopes.pop()
            take=min(k,right-hi)
            right-=take
            cut_right=v
            if take<k:
                slopes.append((v,k-take))
        cuts.append((cut_left,cut_right))
    p=0
    prices=[]
    for a,b in reversed(cuts):
        if a is not None:
            p=max(a,p)
        if b is not None:
            p=min(b,p)
        prices.append(p)
    return prices[::-1]

def check_prices(rows,weights,prices):
    # Only feasibility of the input boxes and capacities is assumed. No optimizer.
    prev_lo=0
    total=0
    assert len(prices)==len(weights)==len(rows)
    for row,w,p,p_next in zip(rows,weights,prices,prices[1:]+[0]):
        _,cap,_,_,lo,hi=row
        capacity=hi-prev_lo if cap is None else min(cap,hi-prev_lo)
        assert capacity>=0 and hi>=lo
        total+=min(0,w-p)*capacity+min((p-p_next)*lo,(p-p_next)*hi)
        prev_lo=lo
    return total

def evaluate(bank,tab,rows,lam,base):
    den=tab[0]
    factor=F(1) if lam is None else lam-1
    a,b=map(lambda x:F(x,10**12),bank['drift_floor_ceil_trillionths'])
    lo_const=factor*core.TICK*a/base[1]
    hi_const=factor*core.TICK*b/base[0]
    lw,uw=[],[]
    for _,cap,j,t,_,_ in rows:
        lo,hi=core.interval(tab,j)
        if t is not None:
            tl,th=core.interval(tab,t)
            lo,hi=tl-hi,th-lo
        lw.append(lo)
        uw.append(-hi)
    lp=construct_prices(rows,lw)
    low=lo_const+F(check_prices(rows,lw,lp),den)
    hp=construct_prices(rows,uw)
    high=hi_const-F(check_prices(rows,uw,hp),den)
    return low.__floor__(),high.__ceil__(),lp

def main():
    bank_file=HERE/'crest_schur_results.json'
    banks=json.loads(bank_file.read_text())['banks']
    ref=json.loads((HERE/'coupled_crest_sweep_6720.json').read_text())
    base=core.baseline()
    banks.append(dict(period=30,denominator=1,numerators={1:1,2:-1,3:-1,5:-1,30:1},
                      min_height=[0,1],max_height=[1,1],drift_floor_ceil_trillionths=[
                          (base[0]*10**12).__floor__(),(base[1]*10**12).__ceil__()]))
    J=ref['J']
    tabs=[core.table(b,J) for b in banks]
    atoms=core.grid(None,J,base[0])
    history=ref['prefix_history']
    assert history[0]==[core.TICK,6*core.TICK//5]
    for prev,target in zip(history,history[1:]):
        rows=core.bounds_for_cells(atoms,*prev)
        vals=[evaluate(b,t,rows,None,base)[:2] for b,t in zip(banks,tabs)]
        assert [max([prev[0]]+[x[0] for x in vals]),min([prev[1]]+[x[1] for x in vals])]==target
    c=F(509,500)
    rows=core.bounds_for_cells(core.grid(c*c,J,base[0]),*history[-1])
    idx=next(i for i,b in enumerate(banks) if b['period']==9699690)
    lo,hi,lp=evaluate(banks[idx],tabs[idx],rows,c*c,base)
    receipt=next(r for r in ref['sweep'] if F(*r['c'])==c)
    assert lo==receipt['paired_lower_ticks']['9699690'] and lo>0
    streaks=[]
    for i,p in enumerate(lp):
        if i==0 or p!=lp[i-1]:
            streaks.append([i,p])
    out={'verified_prefix_transitions':len(history)-1,'period':9699690,'ratio':[509,500],
         'physical_cells':len(rows),'tick_per_unit':core.TICK,'lower_ticks':lo,
         'upper_ticks':hi,'objective':'(psi(c^2 x)-psi(x))/(A30 x) in the limit',
         'price_denominator':tabs[idx][0],'terminal_price':0,
         'price_runs_start_index_and_numerator':streaks,
         'dense_price_sha256':hashlib.sha256(json.dumps(lp,separators=(',',':')).encode()).hexdigest()}
    (HERE/'block_prices_1018.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print('Abel inequalities verified:',len(history)-1,'prefix steps;',len(rows),'paired cells;',lo,'ticks')
if __name__=='__main__':
    main()
