"""A finite-direction upper price for the chiral support, verified by cap residuals."""
from pathlib import Path
import json,sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'w2'))
from mixed import Mixed, F, QPRICE
def charge(j,v,den,prices):
    if not v or len(v)!=len(j.es) or v[0]<=0 or den<=0:raise ValueError('post selector')
    paid=[0]*len(j.cap);total=0
    for u,y in prices:
        if not 0<=u<len(j.raw)or y<0:raise ValueError('post resource price')
        rhs,_,co=j.raw[u];total+=rhs*y
        for i,c in co.items():paid[i]+=c*y
    _,upper=j.costs(v)
    total=total*QPRICE+sum(cap*max(den*z-QPRICE*c,0)for cap,z,c in zip(j.cap,upper,paid))
    return F(total,den*QPRICE)
def check(n,b,path):
    obj=json.loads(path.read_text());v=obj['selector'];j=Mixed(n,b)
    for m,r,es,d in obj['cuts']:j.square(m,r,d,es)
    return v,charge(j,v,obj['denominator'],obj['row_prices'])
