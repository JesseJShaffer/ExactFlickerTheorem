"""Independent primal/dual accounting for an exposed partial-Gram support function."""
from pathlib import Path
import json,sys,gzip,hashlib
from math import gcd

from mixed import Mixed,F,QPRICE,S,ticks,common_den

def info(n,b,j=None,v=None):
    j=j or Mixed(n,b);lo,hi=j.costs(j.stdv if v is None else v)
    # Normalize a linear inequality A*x<=rhs to A/rhs*x<=1.
    # Gram blocks use raw integer entries. Each feature is its 0/1 vector.
    linear=[]
    for i,(rhs,den,co) in enumerate(j.raw):
        if rhs<=0:raise ArithmeticError('zero or negative cap')
        linear.append([rhs,sorted(co.items())])
    blocks=[]
    for m,r,ids in j.blocklist:
        es,gr=j.matrices[m,r];basis=[es[h] for h in ids]
        A=[[gr[a][b] for b in ids] for a in ids]
        features=[]
        for l,(d,f) in enumerate(j.dr):
            if f%m==r:
                ix=[i for i,e in enumerate(basis) if d%e==0]
                if ix:features.append([l,ix])
        blocks.append(dict(M=A,features=features))
    return j,dict(N=n,b=b,caps=j.cap,price_den=QPRICE,price_lo=lo,price_hi=hi,linear=linear,blocks=blocks)

def enclosure(j,v,proof):
    # All charges use a common dyadic unit. Each column price rounds down and
    # each unpaid positive residual rounds up in the final box payment.
    scale=1<<proof['bits'];unit=scale*scale
    caps=j.cap;lin=j.raw;x=list(map(int,proof['x']));y=list(map(int,proof['y']))
    assert len(x)==len(caps) and len(y)<=len(lin) and len(proof['Y_factors'])==len(j.blocklist)
    # Search may append legal Gram projections after the canonical constraint prefix.
    # Their inequalities follow from the uncut residual test below.
    assert all(tag[0]=='gram' for tag in j.tags[len(y):])
    assert all(0<=a<=scale*u for a,u in zip(x,caps)) and min(y)>=0
    paid=[0]*len(caps);upper=sum(y)*scale
    for (rhs,_,co),w in zip(lin,y):
        assert sum(a*x[i] for i,a in co.items())<=rhs*scale
        if w:
            for i,a in co.items():paid[i]+=w*scale*a//rhs
    from collections import defaultdict
    from math import lcm
    accounts=defaultdict(lambda:defaultdict(int))
    for (m,r,ids),factors in zip(j.blocklist,proof['Y_factors']):
        es,M=j.matrices[m,r];k=len(ids)
        factors=[list(map(int,row)) for row in factors]
        assert all(len(row)==k for row in factors)
        rows=[row for row in factors if any(row)]
        for a,i in enumerate(ids):
            for b in range(a+1):
                h=ids[b]
                w=sum(row[a]*row[b] for row in rows)*(1 if a==b else 2)
                if w:
                    upper+=w*M[i][h]
                    accounts[m,r][lcm(es[i],es[h])]+=w
    for (m,r),coeff in accounts.items():
        totals=[0]*(j.n+1)
        for d,a in coeff.items():
            if a:
                for t in range(d,j.n+1,d):totals[t]+=a
        if m==1:
            for t,indices in j.by.items():
                z=totals[t]
                if z:
                    for i in indices:paid[i]+=z
        else:
            for (t,rr),indices in j.modby[m].items():
                if rr!=r:continue
                z=totals[t]
                if z:
                    for i in indices:paid[i]+=z
    xx={i:F(z,scale) for i,z in enumerate(x) if z}
    ok,num=j.cone(xx);assert ok==num
    cl,cu=j.costs(v)
    upper+=sum(cap*max(0,-(-c*unit//QPRICE)-h) for cap,c,h in zip(caps,cu,paid))
    low=F(sum(z*c for z,c in zip(x,cl)),scale*QPRICE)
    high=F(upper,unit);assert low<=high
    return low,high,num

def verify(n,b,proof):
    j=Mixed(n,b);primal,dual,num=enclosure(j,j.stdv,proof)
    return {'support_ticks':[ticks(primal),-ticks(-dual)],'blocks_passed':num}

def path_for(j,v):
    g=0
    for a in v:g=gcd(g,a)
    name=','.join(str(a//g) for a in v)
    h=hashlib.sha256(name.encode()).hexdigest()[:16]
    return Path(__file__).resolve().parent/'seeds'/f'X{j.n}_{j.b}_{h}.bin'

def enclose(j,v):
    path=path_for(j,v)
    if not path.exists():return None
    proof=json.loads(gzip.decompress(path.read_bytes()))
    lo,hi,num=enclosure(j,v,proof)
    return lo,hi

def saturated_path(j,v):
    p=path_for(j,v)
    return p.with_name('A'+p.name[1:])

def saturated(j,v):
    p=saturated_path(j,v)
    if not p.exists():return None
    den,coords=json.loads(gzip.decompress(p.read_bytes()))
    assert isinstance(den,int) and den>0
    xi={int(a):int(b) for a,b in coords}
    assert len(xi)==len(coords) and all(0<=a<len(j.dr) and 0<b<=den*j.cap[a] for a,b in xi.items())
    for rhs,_,coef in j.raw:
        assert sum(u*xi.get(k,0) for k,u in coef.items())<=rhs*den
    x={i:F(a,den) for i,a in xi.items()}
    _,acc=j.residuals(x)
    assert all(a is None or a==0 for rows in acc.values() for row in rows for a in row)
    lo,_=j.costs(v)
    return F(sum(lo[i]*a for i,a in xi.items()),QPRICE*den),x
