"""Transport an exact law into a larger collar, or re-use a valid weaker dual."""
from solver import *
import gzip
from collections import defaultdict
def dims(w,l):
    return ([1,4,8,16] if w==2 else [1,12,36,72])[l]
def radcount(m):return sum(math.gcd(i,m)==1 for i in range(m))
def bounds(c):
    n,w,g,l,o,k,mode=c;q=2*n;L=n*n
    return (L if o else max(0,L-k*q), L+(k if o else k+1)*q)
def read(p):
    return tuple({i:F(z) for i,z in arr} for arr in json.loads(gzip.decompress(p.read_bytes())))
def release(c):
    return HERE/'certificates'/('_'.join(map(str,c))+'.gz')
def val(c,x):
    nr=radcount(dims(c[1],c[3]));return sum((v for j,v in x.items() if j<nr),F())
def embed_primal(c,data,old,x):
    _,_,_,keys,rails,_,meta=data
    targetbase={};
    for i,(key,rail) in enumerate(zip(keys,rails)):targetbase[int(key),int(rail)]=i
    d=geom(old);top=meta[0];xs=defaultdict(F)
    for j,v in x.items():xs[targetbase[int(d[3][j]),int(d[4][j])%top]]+=v
    return dict(xs)
def embed_dual(data,old,y):
    rows=data[5];other=geom(old)[5];by=defaultdict(lambda:defaultdict(list))
    for i,(d,m,r)in enumerate(rows.tolist()):by[d][m].append((r,i))
    Y=defaultdict(F)
    for j,v in y.items():
        d,m,r=map(int,other[j])
        for mod,vec in by[d].items():
            if (not m)or (mod and mod%m==0):
                for t,i in vec:
                    if not m or t%m==r:Y[i]+=v
                break
        else:raise ValueError('no comparable dual row')
    return dict(Y)
def reuse(c,data=None):
    if c[6]:return
    a,b=bounds(c);candp=[];candy=[]
    for p in sorted((HERE/'certificates').glob(f'{c[0]}_{c[1]}_*_0.gz')):
        d=tuple(map(int,p.stem.split('_')))
        if d==c:continue
        l,h=bounds(d)
        if d[2]<=c[2] and d[3]>=c[3] and a<=l and h<=b:candp.append(d)
        if d[2]>=c[2] and d[3]<=c[3] and l<=a and b<=h:candy.append(d)
    known={}
    def load(d):
        if d not in known:known[d]=read(release(d))
        return known[d]
    def value(d):return val(d,load(d)[0])
    if not candp:return
    P=min(candp,key=value);v=value(P)
    Y=None
    if v:
        for d in candy:
            if value(d)==v:Y=d;break
        if Y is None:return
    data=data or geom(c)
    x=embed_primal(c,data,P,load(P)[0]);y=embed_dual(data,Y,load(Y)[1]) if Y else {}
    assert check(data,x,y)
    return x,y
