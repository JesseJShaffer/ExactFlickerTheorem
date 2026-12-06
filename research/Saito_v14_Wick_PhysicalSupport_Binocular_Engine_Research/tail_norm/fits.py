"""Rational maximin optimizers on the cofactor residue and species counters."""
from fractions import Fraction as F
def extreme(vectors,bounds):
    # Translate variables by their lower bounds and make the all-slack basis feasible.
    n=len(bounds);low=[F(a) for a,b in bounds]
    base=[sum(a*b for a,b in zip(v,low)) for v in vectors]
    origin=min(base)-1;m=len(base)+n;sz=n+1+m
    rows=[];rhs=[]
    for i,(v,val) in enumerate(zip(vectors,base)):
        a=[-F(x) for x in v]+[F(1)]+[F(0)]*m;a[n+1+i]=1
        rows.append(a);rhs.append(val-origin)
    for j,(lo,hi) in enumerate(bounds):
        a=[F(0)]*sz;a[j]=1;a[n+1+len(base)+j]=1;rows.append(a);rhs.append(F(hi-lo))
    basis=list(range(n+1,sz));cost=[F(0)]*sz;cost[n]=1;obj=F(0)
    for _ in range(30000):
        col=next((i for i,c in enumerate(cost) if c>0),None)
        if col is None:break
        _,_,h=min((rhs[i]/a[col],basis[i],i)for i,a in enumerate(rows)if a[col]>0)
        pivot=F(rows[h][col]);a=[F(v)/pivot for v in rows[h]];b=rhs[h]/pivot
        for i,u in enumerate(rows):
            if i==h or not u[col]:continue
            f=u[col];rows[i]=[x-f*y for x,y in zip(u,a)];rhs[i]-=f*b
        f=cost[col];cost=[x-f*y for x,y in zip(cost,a)];obj+=f*b
        rows[h]=a;rhs[h]=b;basis[h]=col
    else:raise AssertionError('pivot limit')
    assert max(cost)<=0 and min(rhs)>=0
    x=[low[j]+(rhs[basis.index(j)] if j in basis else 0)for j in range(n)]
    assert min(sum(F(a)*b for a,b in zip(v,x)) for v in vectors)==obj+origin
    return x
def vector(desc,counts):
    res=[sum(counts[i::12])for i in range(12)]
    if desc=='species':return [sum(counts[i:i+12])for i in (0,12,24,36)]
    if desc=='mod6':return [res[i]+res[6+i]for i in range(6)]
    if desc=='mod12':return res
    from scenario import NATIVE
    return [sum(NATIVE[i%6]*v for i,v in enumerate(res)),sum((1 if i%2==0 else -1)*v for i,v in enumerate(res))]
def fit(samples,desc,omit):
    x0=vector(desc,samples[0]);v=[[b-a for a,b in zip(x0,vector(desc,samples[d]))] for d in sorted(samples) if d and d!=omit]
    if desc=='ray':
        line=lambda t:min((a-b)*t+b for a,b in v)
        pts={F(-1),F(1)}
        for a,b in v:
            for z,w in v:
                if a-b!=z-w:
                    t=F(w-b,a-b-z+w)
                    if -1<=t<=1:pts.add(t)
        t=max(sorted(pts),key=line);coeff=[t,1-t]
    else:coeff=extreme(v,[(-2,2)]*len(x0))
    return {'coefficients':list(map(str,coeff)),'training_min':str(min(sum(a*b for a,b in zip(w,coeff))for w in v)),'omitted':omit}
def score(d,c,arr):return sum(F(a)*b for a,b in zip(c,vector(d,arr)))
def forecasts(rows):
    out=[]
    for base,w in sorted({(r['base'],r['W']) for r in rows}):
        s={r['offset']:r['species_mod12'] for r in rows if (r['base'],r['W'])==(base,w)}
        for desc in ('ray','mod6','mod12','species'):
            for omit in (0,455,10):
                a=fit(s,desc,omit);c=a['coefficients'];out.append(dict(base=base,W=w,family=desc,**a,scores={d:str(score(desc,c,q)-score(desc,c,s[0])) for d,q in s.items()}))
    return out
