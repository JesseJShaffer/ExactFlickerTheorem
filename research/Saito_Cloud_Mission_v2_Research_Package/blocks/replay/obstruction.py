"""Primal feasible-measure certificates for the limits of a fixed-bank prefix relaxation.

Every output upper on an infimum and lower on a supremum is backed by an
explicitly reconstructed nonnegative piecewise-constant density.
"""
from fractions import Fraction as F
from bisect import insort
from collections import defaultdict
from pathlib import Path
import json,argparse
import block_frontier as ff

UNIT=10**16

def rooms(lam,J,ell,upper,base):
    cells=ff.physical_grid(lam,J,base)
    rows=[];prev=F(0)
    for hi,_,j,t in cells:
        cap=(UNIT*2*(hi-prev)/base[1]).__floor__()
        rows.append((cap,(ell*UNIT*hi).__ceil__(),(upper*UNIT*hi).__floor__(),j,t))
        prev=hi
    return rows

def primal(rows,weights):
    slopes=[];used=[0]*len(rows);left=right=0
    for i,((capacity,lo,hi,_,_),w) in enumerate(zip(rows,weights)):
        size=max(0,min(capacity,hi-left))
        if size:
            insort(slopes,(w,i,size))
            right+=size
        while left<lo:
            v,k,q=slopes.pop(0); take=min(q,lo-left);left+=take;used[k]+=take
            if q>take:slopes.insert(0,(v,k,q-take))
        while right>hi:
            v,k,q=slopes.pop();take=min(q,right-hi);right-=take
            if q>take:slopes.append((v,k,q-take))
    for v,k,q in slopes:
        if v<0:used[k]+=q
    prefix=0;obj=0
    for (cap,lo,hi,_,_),m,w in zip(rows,used,weights):
        assert 0<=m<=cap
        prefix+=m
        assert lo<=prefix<=hi
        obj+=w*m
    return obj

def evaluate(bs,tabs,rows,lam,aa,bb,base):
    b=bs[bb];db=b['denominator'];bl,bu=map(lambda i:F(i,10**12),b['drift_floor_ceil_trillionths'])
    if aa is None:
        den=db;cl=bl;cu=bu
    else:
        a=bs[aa];da=a['denominator'];al,au=map(lambda i:F(i,10**12),a['drift_floor_ceil_trillionths'])
        den=ff.lcm(da,db);cl=lam*bl-au;cu=lam*bu-al
    cl/=base[1] if cl>=0 else base[0]
    cu/=base[0] if cu>=0 else base[1]
    lo=[];hi=[]
    for *_,j,t in rows:
        if aa is None:
            h,k=ff.core.interval(tabs[bb],j)
        else:
            ami,ama=ff.core.interval(tabs[aa],j);bmi,bma=ff.core.interval(tabs[bb],t)
            h=bmi*(den//db)-ama*(den//da);k=bma*(den//db)-ami*(den//da)
        # Upper integrand for exhibiting a low measure; lower for exhibiting a high one.
        lo.append(k);hi.append(-h)
    inf_upper=cu+F(primal(rows,lo),den*UNIT)
    sup_lower=cl-F(primal(rows,hi),den*UNIT)
    return (inf_upper*ff.TICK).__ceil__(),(sup_lower*ff.TICK).__floor__()

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--output',type=Path,required=True)
    p.add_argument('--L',type=F,default=F('1.0745'));p.add_argument('--U',type=F,default=F('1.0960'))
    p.add_argument('--slots',type=int,default=13440);p.add_argument('--ratios',default='1005,1006,1007,1008,1014,1015,1016,1017')
    args=p.parse_args()
    ell,upper=args.L,args.U;J=args.slots
    bs=ff.load_banks();tabs={k:ff.core.table(b,J) for k,b in bs.items()};base=ff.core.baseline()
    rows=rooms(None,J,ell,upper,base)
    one={k:evaluate(bs,tabs,rows,None,None,k,base) for k in bs}
    fixed=all(F(v[0],ff.TICK)<=ell and F(v[1],ff.TICK)>=upper for v in one.values())
    print('invariant:',fixed,one,flush=True)
    out=[]
    for v in args.ratios.split(','):
        c=F(int(v),1000);lam=c*c
        rows=rooms(lam,J,ell,upper,base)
        pairs={(a,b):evaluate(bs,tabs,rows,lam,a,b,base) for a in bs for b in bs}
        lo=max([e[0] for e in pairs.values()]+[((ell*lam-upper)*ff.TICK).__ceil__(),0])
        # Include direct density cap and direct prefix as further universal upper data.
        hi=min([e[1] for e in pairs.values()]+[((upper*lam-ell)*ff.TICK).__floor__(),(2*(lam-1)/base[1]*ff.TICK).__floor__()])
        rough=max(e[0] for e in pairs.values())
        net=(lo-ff.source_penalty()*hi).__ceil__()
        print(str(c),rough,lo,hi,net,flush=True)
        out.append(dict(ratio=str(c),largest_upper_on_pair_inf=rough,lower_method_upper=lo,
                        upper_method_lower=hi,net_method_upper=net,pair_bounds={f'{a}/{b}':v for (a,b),v in pairs.items()}))
    data=dict(fixed=bool(fixed),invariant_prefix=[str(ell),str(upper)],J=J,scale=ff.TICK,
              limitation='Fixed five bank projections, independent optimization per bank and joint linear prefix boxes, all fixed-grid resolutions, certified by continuum feasible densities.',
              prefix_primal=one,pairs=out)
    args.output.write_text(json.dumps(data,indent=2)+'\n')

if __name__=='__main__':main()
