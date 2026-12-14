"""Reprice the native preflight's tighter raw-period owner-and-rail caps after the seal."""
from pathlib import Path
from functools import lru_cache
from itertools import combinations
from math import prod,lcm,gcd,isqrt
from fractions import Fraction as F
import gzip,json
import numpy as np
from scipy import sparse
from scipy.optimize import linprog
from w1.model import matrix,objectives,validate
from w1.lift import exe,reconstruct

@lru_cache(maxsize=None)
def cap(n,h,m,r):
    H=2*n; L=n*n; U=L+H
    primes=[p for p in range(2,min(n,60)+1) if all(p%d for d in range(2,isqrt(p)+1))]
    def fits(d):return lcm(h*d,m)<=H
    def count(d):
        a=h*d;P=lcm(a,m);g=gcd(a,m);assert P<=H
        if r%g:return 0
        residue=a*(r//g*pow(a//g,-1,m//g)%(m//g)) if m//g>1 else 0
        return (U-residue)//P-(L-residue)//P
    small=[p for p in primes if p<=29]
    best=count(1)
    for t in range(len(small)+1):
        wheel=small[:t];w=prod(wheel)
        if not fits(w):break
        ds=[(1,1)]
        for p in wheel: ds += [(d*p,-c) for d,c in ds]
        def V(b):return sum(c*count(d*b) for d,c in ds)
        K=V(1);best=min(best,K)
        for p in primes:
            if p not in wheel and fits(w*p):
                best=min(best,K-V(p))
        arms=[]
        for p in small[t:]:
            if not fits(w*p) or (arms and not fits(w*p*arms[-1])):break
            arms.append(p)
            moment=lambda k:sum(V(prod(v)) for v in combinations(arms,k))
            best=min(best,(3*K-2*moment(1)+moment(2))//3)
            if len(arms)>=4 and fits(w*prod(arms[-4:])):
                best=min(best,(10*K-10*moment(1)+10*moment(2)-9*moment(3)+6*moment(4))//10)
    return best

def build(n,w,g,l,o,k,capmods):
    data=matrix(exe('geometry'),n,w,g,l,o,k)
    A,b,defs,keys,rr,(top,*_)=data
    mods=tuple(m for m in ([1,4,8,12] if capmods=='full' else [int(z) for z in capmods.split('.')]) if top%m==0)
    groups={}
    for j,key in enumerate(keys):
        h=-int(key)
        if h<=1:continue
        for m in mods:
            if lcm(h,m)<=2*n:
                groups.setdefault((h,m,int(rr[j])%m),[]).append(j)
    tags=sorted(groups); lengths=[len(groups[t]) for t in tags]
    ii=np.repeat(np.arange(len(tags)),lengths);jj=[j for t in tags for j in groups[t]]
    K=sparse.csc_matrix((np.ones(len(jj),'i8'),(ii,jj)),shape=(len(tags),A.shape[1]))
    G=sparse.bmat([[A,None],[K,sparse.eye(len(tags),dtype='i8',format='csc')]],format='csc')
    caps=np.array([cap(n,*tag) for tag in tags],'i8')
    return (G,np.concatenate([b,caps]),defs,keys,rr,None),[np.concatenate([c,np.zeros(len(tags),dtype=bool)]) for c in objectives(keys,rr)],tags

def cases():
    for k in (2,4):
        for mods in ('1','1.4','1.8','1.12','full'):
            yield (128,6,0,3,1,k,mods),[0,1,2]
    for n in (128,256,512):
        for l in (0,1,2,3):yield (n,6,1,l,1,2,'full'),[0]
    yield (256,2,0,3,1,4,'full'),[0,1,2]

def run(root,discover=False):
    archive=root/'w1_post/headcap_proposals.gz'
    seeds={} if discover else json.loads(gzip.decompress(archive.read_bytes()))
    out=[]
    for case,indices in cases():
        d,cs,tags=build(*case)
        G,b,_,keys,rr,_=d;values={}
        for idx in indices:
            c=cs[idx]
            uid=':'.join(map(str,[*case,idx]))
            if discover:
                res=linprog(c.astype(float),A_eq=G,b_eq=b,method='highs-ds',options={'threads':1})
                assert res.success
                x,y=reconstruct(case,(G,b,c.astype('i'),keys,rr,None,None),res.x,res.eqlin.marginals)
                seeds[uid]=[[[int(j),v.numerator,v.denominator] for j,v in sorted(z.items()) if v] for z in (x,y)]
            sol=seeds[uid];v=validate(d,c,*sol)
            values[idx]=str(v)
        out.append(dict(case=list(case),rows=len(tags),maximum_raw_cap_period=2*case[0],optima=values))
    if discover:archive.write_bytes(gzip.compress(json.dumps(seeds,separators=(',',':')).encode(),mtime=0))
    (root/'receipts/w1_preflight_cap_diagnosis.json').write_text(json.dumps(dict(evidence_class='POST_OPENING_FORMULATION_DIAGNOSTIC',rows=out,
        source='Companion preflight w1.py lines 149-173 and 217-221. Exact head/rail inequalities for moduli dividing top from {4,8,12} were enabled before pricing the two lane objectives. Base collar uses phase-equality rows; this diagnostic adds raw head-specific cap inequalities.'),sort_keys=True,separators=(',',':'))+'\n')
