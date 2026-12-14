"""Source-only primorial moments, common caps, gear and uniform residual controls."""
import json
from pathlib import Path
from fractions import Fraction as F
from common import *
from prices import SCALE as S,log_interval,ceil_div as up
HERE=Path(__file__).resolve().parent
def div(x,y):
    assert y[0]>0
    return min(a*S//b for a in x for b in y),max(up(a*S,b) for a in x for b in y)
def ceil_ratio(x,y):return min(up(a,b) for a in x for b in y)
def calc(n,w,xd):
    lo=n*n;u=lo+2*n;ll=log_interval(lo);mass=count(n,w);vs={}
    for p in head(n):
        if w%p==0:continue
        pe=p;e=0
        while pe<=u:e+=count(n,w,pe);pe*=p
        if e:vs[p]=e
    K=tuple(sum(e*log_interval(p)[i] for p,e in vs.items())for i in (0,1))
    B=mass*ll[0]-K[1],mass*ll[1]-K[0]
    ds=[d for d in range(2,n+1) if gcd(d,w)==1]
    h={d:(2*n*S//d,up(2*n*S,d)) for d in ds}
    g={d:[xd[d]*t for t in log_interval(lo,d)] for d in ds}
    H=tuple(sum(h[d][i] for d in ds)for i in (0,1))
    G=tuple(sum(g[d][i] for d in ds)for i in (0,1))
    upper=F(offsets(n,w),lo)
    if w==2:assert upper<=1+F(1,n)
    if w==6:assert upper<=F(2,3)+F(1,n)
    base={'M':mass,'M_exact_period':2*n%w==0,'head_exponents':vs,'K':K,'B':B,'H':H,'G':G,'B_over_H':div(B,H),
          'R_strict_upper':str(upper),'cap_models':{}}
    phi=sum(gcd(j,w)==1 for j in range(w))
    if 2*n%w==0:assert mass==2*n//w*phi
    diff=B[0]-G[1],B[1]-G[0]
    lower=ceil_ratio(diff,ll)
    high=max((diff[1]+up(upper.numerator*S,upper.denominator))//v for v in ll)
    assert lower==high
    base['individual_charge_count']=lower
    for name in ('Global','Heron2','Heron3','Heron4','Dyad','Fib','Lucas','Fib_raw','Lucas_raw'):
        if w>6 and name in ('Dyad','Fib','Lucas','Fib_raw','Lucas_raw'):continue
        groups=segments(n,w,name.split('_')[0],not name.endswith('_raw'))
        caps=[]
        for band in groups:
            hb=tuple(sum(h[d][i] for d in band)for i in (0,1))
            gb=tuple(sum(g[d][i] for d in band)for i in (0,1))
            caps.append(div(gb,hb))
        c=max(z[0]for z in caps),max(z[1]for z in caps)
        a=B[0]-up(c[1]*H[1],S);b=B[1]-c[0]*H[0]//S
        floor=max(0,ceil_ratio((a,b),ll))
        base['cap_models'][name]={'common_C':c,'count_lower':floor,'bands':len(groups)}
    return base
def main():
    rec=[]
    for n in NS:
        xd=mixed(n)
        rec.append(dict(N=n,mixed_counts={d:c for d,c in enumerate(xd) if c},pillars={w:calc(n,w,xd) for w in WS}))
    data=dict(evidence_class='CERTIFIED_FINITE',target_label_queries=0,scale=S,rows=rec)
    (HERE/'pillar_forecast.json').write_text(json.dumps(data,separators=(',',':'),sort_keys=True)+'\n')
if __name__=='__main__':main()
