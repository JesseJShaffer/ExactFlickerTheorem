"""Verify one higher-resolution bank using the certified 13,440-slot prefix inputs."""
from pathlib import Path
import argparse,json
from fractions import Fraction as F
import block_frontier as ff

def encode(p):
    return [[i,str(k)] for i,k in enumerate(p) if i==0 or k!=p[i-1]]

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--prior',type=Path,required=True);p.add_argument('--output',type=Path,required=True)
    p.add_argument('--slots',type=int,default=53760);p.add_argument('--ratios',default='1007,1008,1009,1015,1016,1017')
    args=p.parse_args()
    m=json.loads(args.prior.read_text());assert m['cap']=='bt';mode=m['cap'];J=args.slots
    banks=ff.load_banks();base=ff.core.baseline();w=223092870;tabs={w:ff.core.table(banks[w],J)}
    lo,hi=m['prefix_history'][-1];hist=[[lo,hi]]
    cells=ff.physical_grid(None,J,base,mode)
    for i in range(5):
        rows=ff.core.bounds_for_cells(cells,lo,hi)
        l,u,*_=ff.extremize(banks,tabs,rows,None,None,w)
        lo,hi=max(lo,l),min(hi,u);hist.append([lo,hi])
    result=[]
    for v in args.ratios.split(','):
        c=F(int(v),1000);lam=c*c
        rows=ff.core.bounds_for_cells(ff.physical_grid(lam,J,base,mode),lo,hi)
        l,u,lp,up,d=ff.extremize(banks,tabs,rows,lam,w,w)
        n=(l-ff.source_penalty()*u).__floor__()
        print(str(c),l,u,n,flush=True)
        result.append(dict(c=str(c),prime=l,upper=u,net=n,cells=len(rows),den=d,lower_price_runs=encode(lp),upper_price_runs=encode(up)))
    args.output.write_text(json.dumps(dict(J=J,ticks=ff.TICK,period=w,cap=mode,source=args.prior.name,
                                            refinements=hist,blocks=result),separators=(',',':'))+'\n')
if __name__=='__main__':main()
