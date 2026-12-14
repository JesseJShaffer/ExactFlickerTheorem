"""Independent exact maximin upper bound from a mixture of active offsets."""
from fractions import Fraction as F
from itertools import combinations

def reduce_rows(rows,n):
    data=[list(map(F,r)) for r in rows];pivots=[];k=0
    for j in range(n):
        hit=next((h for h in range(k,len(data)) if data[h][j]),None)
        if hit is None:continue
        data[k],data[hit]=data[hit],data[k];p=data[k][j]
        data[k]=[x/p for x in data[k]]
        for h,r in enumerate(data):
            if h!=k and r[j]:
                t=r[j];data[h]=[x-t*y for x,y in zip(r,data[k])]
        pivots.append(j);k+=1
    if any(row[-1] for row in data[k:]):return None
    return data[:k],pivots

def certify(samples,desc,fit):
    from fits import vector
    c=list(map(F,fit['coefficients']));omit=fit['omitted'];v0=vector(desc,samples[0]);level=F(fit['training_min'])
    offsets=[];rows=[];intercepts=[];radius=1 if desc=='ray' else 2
    for d,counts in sorted(samples.items()):
        if d==0 or d==omit:continue
        v=[y-x for y,x in zip(vector(desc,counts),v0)]
        if sum(a*b for a,b in zip(c,v))!=level:continue
        offsets.append(d);rows.append([v[0]-v[1]] if desc=='ray' else v);intercepts.append(v[1] if desc=='ray' else 0)
    co=c[:1] if desc=='ray' else c
    n=len(offsets);assert n and all(abs(z)<=radius for z in co)
    mandatory=[[1]*n+[1]];optional=[];cols=list(zip(*rows))
    for j,a in enumerate(co):
        eq=list(cols[j])+[0]
        (mandatory if abs(a)<radius else optional).append(eq)
    for i in range(n):optional.append([int(i==k) for k in range(n)]+[0])
    result=reduce_rows(mandatory,n);assert result;basis,ind=result
    for extra in combinations(optional,n-len(ind)):
        result=reduce_rows(basis+list(extra),n)
        if result is None:continue
        equations,piv=result
        if len(piv)!=n:continue
        y=[r[-1] for r in equations]
        if min(y)<0:continue
        mean=[sum(m*v for m,v in zip(y,col)) for col in cols];inter=sum(m*a for m,a in zip(y,intercepts))
        upper=inter+radius*sum(map(abs,mean))
        if upper==level:
            assert sum(y)==1
            return {'active_mixture':{str(d):str(w) for d,w in zip(offsets,y) if w},'mean_vector':list(map(str,mean)),
                    'average_intercept':str(inter),'certified_upper':str(upper)}
    raise AssertionError('active-offset upper certificate missing')
