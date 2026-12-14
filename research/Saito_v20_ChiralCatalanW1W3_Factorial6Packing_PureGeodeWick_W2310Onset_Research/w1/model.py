"""Exact checks for a proposed sparse collar law and price vector."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import lcm
from pathlib import Path
import subprocess
import numpy as np
from scipy.sparse import csc_matrix


@lru_cache(maxsize=1)
def matrix(exe,n,w,grid,lev,side,k):
    params=[n,w,grid,lev,side,k,0]
    raw=subprocess.check_output([str(exe),*map(str,params)])
    nr,nc,nz,top,p2,matching,legal=map(int,np.frombuffer(raw,'<i4',7))
    offset=28
    def read(count,typ='<i4'):
        nonlocal offset
        arr=np.frombuffer(raw,typ,count,offset)
        offset+=arr.nbytes
        return arr
    b=read(nr)
    rows=read(nr*3).reshape(nr,3)
    ptr=read(nc+1)
    indices=read(nz)
    keys=read(nc,'<i8')
    rails=read(nc)
    assert offset==len(raw) and min(ptr)==0 and max(ptr)==nz
    A=csc_matrix((np.ones(nz,dtype=np.int64),indices,ptr),shape=(nr,nc))
    return A,b,rows,keys,rails,(top,p2,matching,legal)


def objectives(keys,rails):
    prime=keys==-1
    return [prime, prime&(rails%4==1),prime&(rails%4==3)]


def make_vector(proposal):
    entries=[]
    for i in np.flatnonzero(abs(proposal)>1e-8):
        value=Fraction(float(proposal[i])).limit_denominator(10**5)
        entries.append([int(i),value.numerator,value.denominator])
    return entries


def checked(entries,size):
    out={}
    for i,a,b in entries:
        if type(i) is not int or not 0<=i<size or i in out or b<=0:
            raise ValueError('witness index, duplicate, or denominator')
        out[i]=Fraction(a,b)
    return out


def validate(data,c,xs,ys):
    A,b,rows,keys,rails,meta=data
    nr,nc=A.shape
    x=checked(xs,nc); y=checked(ys,nr)
    if any(t<0 for t in x.values()):
        raise ValueError('negative primal coefficient')
    den=lcm(*(v.denominator for v in x.values()))
    max_abs=sum(abs(t.numerator*(den//t.denominator)) for t in x.values())
    if max_abs+(1+int(max(b)))*den < 2**62:
        vx=np.zeros(nc,dtype=np.int64)
        for j,v in x.items(): vx[j]=v.numerator*(den//v.denominator)
        if not np.array_equal(A@vx,b.astype(np.int64)*den):
            raise ValueError('primal equality')
    else:
        totals=[0]*nr
        for j,v in x.items():
            coef=v.numerator*(den//v.denominator)
            for i in A.indices[A.indptr[j]:A.indptr[j+1]]: totals[i]+=coef
        if any(t!=int(rhs)*den for t,rhs in zip(totals,b)):raise ValueError('primal equality')
    den=lcm(*(v.denominator for v in y.values()))
    max_abs=sum(abs(t.numerator*(den//t.denominator)) for t in y.values())
    if max_abs+den < 2**62:
        vy=np.zeros(nr,dtype=np.int64)
        for i,v in y.items(): vy[i]=v.numerator*(den//v.denominator)
        if np.any(A.T@vy>den*c.astype(np.int64)):raise ValueError('dual inequality')
    else:
        yi={i:v.numerator*(den//v.denominator) for i,v in y.items()}
        for j,cc in enumerate(c):
            if sum(yi.get(i,0) for i in A.indices[A.indptr[j]:A.indptr[j+1]])>den*int(cc):
                raise ValueError('dual inequality')
    primal=sum((int(c[j])*v for j,v in x.items()),Fraction())
    dual=sum((int(b[i])*v for i,v in y.items()),Fraction())
    if primal!=dual:raise ValueError('duality gap')
    return primal


@lru_cache(maxsize=200000)
def species(s):
    """Called only for source-generated smooth donor keys."""
    if s<=1:raise ValueError('positive smooth composite expected')
    rem=s;exps=[];p=2
    while p*p<=rem:
        e=0
        while rem%p==0:rem//=p;e+=1
        if e:exps.append(e)
        p=3 if p==2 else p+2
    if rem>1:exps.append(1)
    k=exps.count(1);j0=sum(e%2==0 for e in exps)
    ell=sum(e>=3 and e%2==1 for e in exps)
    shared=sum(e>=5 and e%2==1 for e in exps)
    j=j0+shared
    assert j-shared==j0
    if k and not j0 and not ell: name='P^'+(str(k) if k<6 else '6+')
    elif not k and not ell: name=('SQ/SQ' if j0>1 else 'SQ-A' if exps[0]==2 else 'SQ-B')
    elif not k and not j0: name=('C/C' if ell>1 else 'C-A' if exps[0]==3 else 'SQ-A/C-A' if exps[0]==5 else 'SQ-B/C-A')
    else: name='/'.join(a for a,v in [('P',k),('SQ',j0),('C',ell)] if v)
    return name,j,shared,j0,sum(exps)


def tomography(keys,xs):
    counts=Counter(); terms=Counter()
    for j,a,b in xs:
        s=int(keys[j])
        if s<0:continue
        name,jj,shared,j0,omega=species(s)
        group=(name,jj,shared,j0,1 if s%4==1 else -1)
        v=Fraction(a,b)
        counts[group]+=v
        terms[group]+=v/(s*s)
    def frac(v):return [v.numerator,v.denominator]
    return [[*key,frac(counts[key]),frac(terms[key])] for key in sorted(counts)]
