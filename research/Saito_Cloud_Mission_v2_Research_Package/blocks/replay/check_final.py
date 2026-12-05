"""Recompute the prefix inequalities and independently evaluate stored final prices."""
from fractions import Fraction as F
from pathlib import Path
import json
import block_frontier as f

R=Path(__file__).resolve().parent.parent

def expand(runs,count):
    idx=[n for n,_ in runs];values=[int(v) for _,v in runs]
    assert idx[0]==0 and idx==sorted(set(idx)) and idx[-1]<count
    return [v for a,b,v in zip(idx,idx[1:]+[count],values) for _ in range(b-a)]

def verify_prefix(banks,tabs,level,history,a):
    cells=f.physical_grid(None,level,a,'bt')
    for (lo,hi),(l,h) in zip(history,history[1:]):
        rows=f.core.bounds_for_cells(cells,lo,hi)
        sides=[f.extremize(banks,tabs,rows,None,None,k)[:2] for k in tabs]
        assert (l,h)==(max([lo]+[s[0] for s in sides]),min([hi]+[s[1] for s in sides]))

def main():
    result=json.loads((R/'r53760.json').read_text())
    prior=json.loads((R/result['source']).read_text())
    banks=f.load_banks();a=f.core.baseline();T=f.TICK
    assert prior['prefix_history'][0]==[T,6*T//5]
    verify_prefix(banks,{k:f.core.table(b,prior['J']) for k,b in banks.items()},prior['J'],prior['prefix_history'],a)
    w=result['period'];b=banks[w];J=result['J'];tab=f.core.table(b,J)
    assert result['refinements'][0]==prior['prefix_history'][-1]
    verify_prefix(banks,{w:tab},J,result['refinements'],a)
    lb,ub=result['refinements'][-1]
    loA,hiA=[F(i,10**12) for i in b['drift_floor_ceil_trillionths']]
    for item in result['blocks']:
        lam=F(item['c'])**2
        rows=f.core.bounds_for_cells(f.physical_grid(lam,J,a,'bt'),lb,ub)
        low=[];up=[]
        for *_,j,t,lb_i,hi_i in rows:
            jl,jh=f.core.interval(tab,j);tl,th=f.core.interval(tab,t)
            low.append(tl-jh);up.append(jl-th)
        n=len(rows);d=b['denominator'];assert n==item['cells'] and d==item['den']
        aa=f.check_prices(rows,low,expand(item['lower_price_runs'],n))
        bb=f.check_prices(rows,up,expand(item['upper_price_runs'],n))
        # Use independent enclosure even when right and left employ the same bank.
        l=(lam*loA-hiA)*T/a[1]+F(aa,d)
        u=(lam*hiA-loA)*T/a[0]-F(bb,d)
        l,u=l.__floor__(),u.__ceil__()
        assert item['prime']==l and item['upper']==u
        assert item['net']==(l-f.source_penalty()*u).__floor__()
    print('Verified both price arrays on all',len(result['blocks']),'paired grids and every prefix refinement.')
if __name__=='__main__':main()
