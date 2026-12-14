from model import *
from math import lcm
import numpy as np
from scipy.optimize import linprog
from scipy import sparse
import warnings
warnings.filterwarnings('ignore', 'Unrecognized options detected')

def wpath(n,w,k,stage):
    return HERE/'witnesses'/f'{n}_{w}_{k}_{stage}.json'
def prep(n,w,k):
    a,b,rr,keys,nb=geom(n,w,k);cap,lo,hi,B,C=resources(n,w)
    primes=set(ex.primes(n))
    cp={j:cap[-int(d)] for j,d in enumerate(keys[:nb]) if -int(d) in primes}
    sp={j for j in cp if -int(keys[j])<=isqrt(2*n)}
    return a,b,rr,keys,nb,cp,sp,lo,hi,B,C

def evaluate(data,stage,cert,mode='one'):
    a,b,rr,keys,nb,cp,sp,lo,hi,B,C=data
    ps=set(cp)
    idx={int(s):i for i,s in enumerate(keys)}
    rid={int(d):i for i,d in enumerate(rr)}
    yy={rid[int(d)]:F(v) for d,v in cert.get('y',{}).items()};g=F(cert.get('gamma','0'));h=F(cert.get('eta','0'))
    assert g>=0 and h>=0 and (stage>=2 or not g) and (stage>=3 or not h)
    # v is a dual proposal. Reprice every legal column and repair the unit row.
    scale=lcm(*(v.denominator for v in yy.values()),g.denominator*(1<<80),h.denominator)
    ys=[0]*len(b)
    for i,v in yy.items():ys[i]=int(v*scale)
    gi=int(g*scale/(1<<80));hh=int(h*scale)
    ind,ptr=a.indices,a.indptr
    cost=set([0]) if mode=='one' else sp if mode=='small' else ps
    bound=cp if stage>=1 else {}
    skip={0} if mode!='one' else set()
    excess=[]
    for j,key in enumerate(keys):
        z=sum(ys[int(i)] for i in ind[ptr[j]:ptr[j+1]])-(scale if j in cost else 0)
        if gi and 1<=j<nb:z-=gi*lo[-int(key)]
        if j in sp:z-=hh
        excess.append(z)
    loss=max([0]+[u for j,u in enumerate(excess) if j not in bound and j not in skip])
    lower=F(sum(v*int(t) for v,t in zip(ys,b))-gi*B-hh*C-loss*int(b[0])-sum(cap*max(0,excess[j]-loss) for j,cap in bound.items()),scale)
    lower=max(F(),lower)
    val=None
    if 'x' in cert:
        x={idx[int(d)]:F(v) for d,v in cert['x'].items()}
        assert all(v>=0 for v in x.values())
        den=lcm(*(v.denominator for v in x.values()));counts=[0]*len(b)
        for j,t in x.items():
            iv=int(t*den)
            for i in ind[ptr[j]:ptr[j+1]]:counts[int(i)]+=iv
        assert all(v==int(t)*den for v,t in zip(counts,b))
        assert all(x.get(j,0)<=cap for j,cap in bound.items())
        if mode!='one':assert x.get(0,0)==0
        if stage>=2:assert sum(hi[-int(keys[j])]*t for j,t in x.items() if 1<=j<nb)<=B
        if stage>=3:assert sum(x.get(j,F()) for j in sp)<=C
        val=sum((x.get(j,F()) for j in cost),F())
        assert lower<=val
    return lower,val

def discover(data,stage,mode='one',timeout=25):
    a,b,rr,keys,nb,cp,sp,lo,hi,B,C=data
    obj=np.zeros(len(keys))
    ix=[0] if mode=='one' else list(sp if mode=='small' else cp)
    obj[ix]=1
    bound=np.empty((len(keys),2));bound[:,0]=0;bound[:,1]=np.inf
    if stage:
        for j,z in cp.items():bound[j,1]=z
    if mode!='one':bound[0,1]=0
    rows=[];limits=[]
    if stage>=2:
        js=list(range(1,nb))
        rows.append(sparse.csr_matrix(([lo[-int(keys[j])]/(1<<80) for j in js],([0]*len(js),js)),shape=(1,len(keys))));limits.append(B/(1<<80))
    if stage>=3:
        js=list(sp);rows.append(sparse.csr_matrix(([1]*len(js),([0]*len(js),js)),shape=(1,len(keys))));limits.append(C)
    r=linprog(obj,A_eq=a,b_eq=b,A_ub=sparse.vstack(rows) if rows else None,b_ub=limits or None,bounds=bound,method='highs',options={'time_limit':timeout,'threads':1})
    if not r.success:return {}
    def yseed(den):
        zz=rc.rational_vector(r.eqlin.marginals,den)
        out={'y':{str(int(rr[i])):str(v) for i,v in zz.items() if v}}
        if stage>=2:out['gamma']=str(F(-float(r.ineqlin.marginals[0])).limit_denominator(den))
        if stage>=3:out['eta']=str(F(-float(r.ineqlin.marginals[1])).limit_denominator(den))
        return out
    best={};lb=F()
    for den in (256,1000000,2**64):
        zz=yseed(den)
        low,_=evaluate(data,stage,zz,mode)
        if low>lb:best=zz;lb=low
    for den in (256,100000,2**30):
        x=rc.rational_vector(r.x,den)
        zz={**best,'x':{str(int(keys[j])):str(v) for j,v in x.items() if v}}
        try:
            low,up=evaluate(data,stage,zz,mode);return zz
        except AssertionError:pass
    x=rc.exact_active(a,b,r.x)
    if x is not None:
        zz={**best,'x':{str(int(keys[j])):str(v) for j,v in x.items() if v}}
        try:
            low,up=evaluate(data,stage,zz,mode);return zz
        except AssertionError:pass
    return best

def gen(n,w,k,stages=(1,2,3),timeout=20):
    data=prep(n,w,k);prev=None
    for stage in stages:
        path=wpath(n,w,k,stage)
        if path.exists():z=json.loads(path.read_bytes())
        else:
            z=None
            if prev and 'x' in prev:
                try:
                    low,up=evaluate(data,stage,prev)
                    if low==up:z=prev
                except AssertionError:pass
            if z is None:
                z=discover(data,stage,timeout=timeout)
                if prev and evaluate(data,stage,{k:v for k,v in prev.items() if k!='x'})[0]>evaluate(data,stage,z)[0]:
                    z={**{k:v for k,v in prev.items() if k!='x'},**({'x':z['x']} if 'x' in z else {})}
            dump(path,z)
        low,up=evaluate(data,stage,z);print(n,w,k,stage,float(low),float(up) if up is not None else None,'exact',low==up,flush=True)
        prev=z

if __name__=='__main__':
    n,w=map(int,sys.argv[1:3])
    for k in map(int,sys.argv[3:]):gen(n,w,k)
