"""Objective proposals on the P1=0 face and strict Grid B capped law."""
from pathlib import Path
import itertools, json, sys, gzip, math
from fractions import Fraction
import numpy as np
from scipy import sparse
from scipy.optimize import linprog
from w1.advanced import solve
from w1.lift import exe,reconstruct
from w1.model import matrix,objectives,validate,species,checked

def cap(n,h):
    Q=2*n;budget=Q//h;L=n*n;U=L+Q
    def C(d):
        assert h*d<=Q
        return U//(h*d)-L//(h*d)
    prs=[p for p in range(2,budget+1) if all(p%v for v in range(2,math.isqrt(p)+1))]
    best=C(1)
    for p in prs:best=min(best,C(1)-C(p))
    rad=1;div=[(1,1)]
    for p in prs:
        if rad*p>budget:break
        rad*=p;div += [(d*p,-s) for d,s in div]
        best=min(best,sum(s*C(d) for d,s in div))
    for order in (2,4,6):
        active=[]
        for p in prs:
            if math.prod((active+[p])[-order:])>budget:break
            active.append(p)
        total=C(1)
        for k in range(1,min(len(active),order)+1):
            total+=(-1)**k*sum(C(math.prod(t)) for t in itertools.combinations(active,k))
        best=min(best,total)
    return best

def guard(n,l):
    data=matrix(exe('geometry'),n,6,1,l,1,2)
    A,b,rows,keys,rails,meta=data
    heads=sorted(set(map(int,-keys[keys< -1])))
    ri={h:i for i,h in enumerate(heads)}
    cols=np.flatnonzero(keys< -1)
    K=sparse.csc_matrix((np.ones(len(cols),dtype='i8'),([ri[-int(keys[j])] for j in cols],cols)),shape=(len(heads),len(keys)))
    caps=[cap(n,h) for h in heads]
    cost=(keys==-1).astype(int)
    r=linprog(cost,A_eq=A,b_eq=b,A_ub=K,b_ub=caps,method='highs-ds',options={'threads':1})
    if not r.success or r.fun>1e-7:return None
    from w1.model import make_vector
    x=make_vector(r.x)
    try:validate(data,cost,x,[])
    except ValueError:
        aug=sparse.bmat([[A,None],[K,sparse.eye(len(heads),format='csc',dtype='i8')]],format='csc')
        # Exact rational reconstruction uses 0/1 incidence and nonnegative slack.
        from w1.lift import sparse_exact
        v=np.concatenate((r.x,r.ineqlin.residual)); bb=np.concatenate((b,caps))
        ans=sparse_exact(aug,bb,v,tol=1e-8,small_den=128)
        if ans is None:ans=sparse_exact(aug,bb,v)
        if ans is None:return None
        x=[[int(j),t.numerator,t.denominator] for j,t in sorted(ans.items()) if j<len(keys) and t]
        validate(data,cost,x,[])
    vals=checked(x,A.shape[1])
    for h,cc in zip(heads,caps):
        assert sum((vals.get(int(j),0) for j in np.flatnonzero(keys==-h)),Fraction())<=cc
    return {'x':x,'heads_caps':list(zip(heads,caps)),'level':l,'N':n}

def onface(n,w,k):
    data=matrix(exe('geometry'),n,w,0,3,1,k)
    A,b,rs,keys,rails,meta=data
    keep=keys!=-1
    data=(A[:,keep],b,rs,keys[keep],rails[keep],meta)
    keys=data[3]
    species_data=[species(int(s)) if s>0 else (None,0,0,0,0) for s in keys]
    objectives=[np.array([v[-1]>=4 for v in species_data],dtype='i'),np.array([-int(v[0]=='P^3') for v in species_data],dtype='i')]
    return data,objectives

if __name__=='__main__':
    out=Path(sys.argv[1]); laws=[]
    for n in (128,256,512):
        for l in (0,1,2,3):laws.append(guard(n,l))
    (out/'guard.data').write_text(json.dumps(laws,separators=(',',':')))
    print('guards',sum(x is not None for x in laws),flush=True)
    for n in (512,1024,2048,4096):
        for w in (2,6):
            stages=[]
            for p in Path('/mission/w1/parent').glob(f'{n}_{w}_0_3_1_*_0.gz'):
                k=int(p.stem.split('_')[-2]);first=json.loads(gzip.decompress(p.read_bytes()))[0][0][0]
                if first>=(8 if w==2 else 24):stages.append(k)
            if not stages:continue
            k=min(stages);params=(n,w,0,3,1,k)
            data,cc=onface(n,w,k)
            for idx,c in enumerate(cc):
                try:
                    sol=solve(data,c,params)
                    if sol:(out/f'ablation_{n}_{w}_{k}_{idx}.data').write_text(json.dumps(sol,separators=(',',':')))
                    print('ablation',params,idx,bool(sol),flush=True)
                except Exception as e:print('unclosed',params,idx,repr(e),flush=True)
