"""Matched sub-half placements translated by lcm(840,2310) without resetting either wave."""
from shared import *
from gold21 import source_sheet,take,dispersion,TILES
import numpy as np

def run():
    old=read(B20/'t4.json')['rows'];out=[];period=math.lcm(840,2310)
    for n in range(10,20):
        E0=math.factorial(n);rows=[r for r in old if r['n']==n];g=(n-1)*(n-2)//2
        ps=common20.history.primes(math.isqrt(E0+10+max(r['d'] for r in rows)))
        for d in sorted({r['d'] for r in rows}):
            group=[r for r in rows if r['d']==d];width=max(r['width'] for r in group)
            # Smallest translate of the donor origin making the new middle sub-half on every rail.
            shift=max(0,1+((E0+d+10)//4-10081-2*g)//period)*period
            start=10081+shift
            if start+2*g>(E0+10)//2:
                out.extend(dict(n=n,E=r['E'],A=r['A'],d=d,pop=0,charts=[],shift=shift) for r in group)
                continue
            lower=source_sheet(start,start+width+2*g,ps)
            lo=E0-start-width-2*g
            stocks=source_sheet(lo,E0+10-start,ps);offers=source_sheet(lo+d,E0+d+10-start,ps)
            for r in group:
                E,A=r['E'],r['A'];F=E+d
                a=np.arange(start+2*g,start+r['width'],2,dtype=np.int64)
                a=a[(2*a<=E)&(4*a>F)]
                if not len(a):
                    out.append(dict(n=n,E=E,A=A,d=d,pop=0,charts=[],shift=shift));continue
                assert shift%A==0 and (4*a>F).all()
                clear=take(lower,a)[0]==0;prior=take(stocks,E-a)[0]
                hit=take(offers,F-a)[0]
                y=common20.history.root(int(F-a[0]),3)
                stock=clear&(prior==0);release=clear&(prior>0)&(np.gcd(E-a,d)==1)
                head=(hit>0)&(hit<=y);tail=hit>y
                charts=[]
                for w,m in TILES:
                    vals=[dispersion(a,b&~head,tail,w,m) for b in (stock,release)]
                    exact=int(((stock|release)&(hit==0)).sum())
                    assert sum(v[0] for v in vals)<=exact
                    charts.append([w,m,sum(v[0] for v in vals),sum(v[1] for v in vals),sum(v[2] for v in vals),exact])
                out.append(dict(n=n,E=E,d=d,A=A,shift=shift,pop=len(a),first=int(a[0]),last=int(a[-1]),charts=charts))
    return out
if __name__=='__main__':emit('matched',run())

