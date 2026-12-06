"""Prospective collar LP. HiGHS proposes weights; all accepted values have exact certificates."""
from collections import defaultdict
from fractions import Fraction
from functools import cache
from math import gcd, isqrt, lcm
from pathlib import Path
import hashlib
import json
import os
import subprocess
import sys
import tempfile

import numpy as np
from scipy import sparse
from scipy.optimize import linprog

BASE = Path(__file__).resolve().parent
ROOT = BASE.parent
QLOG = 1 << 66

def wheel_terms(w):
    terms=[(1,1)]
    for p in range(2,w+1):
        if w%p==0:
            while w%p==0:w//=p
            terms += [(p*j,-mu) for j,mu in terms]
    return terms

@cache
def wheel_prefix(w):
    return tuple(sum(gcd(j,w)==1 for j in range(1,r+1)) for r in range(w+1))

def count(n,terms,d):
    assert 1<=d<=2*n
    w=max(j for j,_ in terms)
    assert gcd(d,w)==1
    prefix=wheel_prefix(w)
    def count_to(x):
        tiles,rest=divmod(x//d,w)
        return tiles*prefix[-1]+prefix[rest]
    return count_to(n*n+2*n)-count_to(n*n)

@cache
def rows(n,w):
    q=2*n
    composite=bytearray(q+1)
    for p in range(2,isqrt(q)+1):
        if not composite[p]:composite[p*p::p]=bytes([1])*((q-p*p)//p+1)
    terms=wheel_terms(w)
    r=[d for d in range(1,q+1) if gcd(d,w)==1 and (d<=n or composite[d])]
    return {d:b for d in r if (b:=count(n,terms,d))>0}

def interval(n,kind,param):
    l=n*n;u=l+2*n
    if kind=='SYM':return ((param-1)*l//param,max(u,(param+1)*l//param),0)
    if kind=='BUF':return (l-param*2*n,u+param*2*n,0)
    if kind=='OMEGA3':return (1,u,3)
    if kind=='T2b':return (l,u,0)
    raise ValueError(kind)

def binary():
    src=BASE/'generate.cpp'
    exe=Path(tempfile.gettempdir())/('saito_v17_collar_'+hashlib.sha256(src.read_bytes()).hexdigest()[:16])
    if not exe.exists():
        tmp=exe.with_suffix('.'+str(os.getpid()))
        subprocess.run(['g++','-O3','-std=c++17',str(src),'-o',str(tmp)],check=True)
        os.replace(tmp,exe)
    return exe

def divisors(d):
    a=[1];m=d
    for p in range(2,isqrt(d)+1):
        if m%p==0:
            new=[];pk=1
            while m%p==0:
                m//=p;pk*=p;new.extend(k*pk for k in a)
            a+=new
        if p*p>m:break
    if m>1:a.extend([k*m for k in a])
    return a

def matrix(n,w,kind,param,limits=None):
    h=rows(n,w); rr=np.array(list(h),dtype='i');b=np.array(list(h.values()),dtype='i')
    ids=np.full(2*n+1,-1,dtype='i');ids[rr]=np.arange(rr.size,dtype='i')
    lo,hi,omega=limits or interval(n,kind,param)
    assert lo>=0 and hi<2**32
    out=subprocess.run([str(binary()),str(n),str(w),str(lo),str(hi),str(omega)],check=True,stdout=subprocess.PIPE).stdout
    raw=np.frombuffer(out,dtype='<u4')
    # Data stores s then its full list of visible head divisors. The target and
    # all legal mixed columns come first and have independent identifiers.
    keys=[]; idx=[];ptr=[0]
    for d in rr[rr<=n]:
        keys.append(-int(d))
        ds=divisors(int(d))
        idx.extend(ds);ptr.append(len(idx))
    nbase=len(keys)
    j=0
    while j<raw.size:
        s,k=map(int,raw[j:j+2]);j+=2
        keys.append(s);idx.extend(raw[j:j+k]);j+=k;ptr.append(len(idx))
    indices=ids[np.array(idx,dtype='i')]
    assert np.min(indices)>=0
    A=sparse.csc_matrix((np.ones(len(idx),dtype=np.int8),indices,np.array(ptr,dtype='i')),shape=(len(rr),len(keys)))
    return A,b,rr,np.array(keys,dtype='i8'),nbase

def rational_vector(v,den):
    return {i:Fraction(float(v[i])).limit_denominator(den) for i in np.flatnonzero(abs(v)>1e-11)}

def exact_check(a,b,x,y):
    """Integer scaling when representable; unbounded Python integers otherwise."""
    xden=lcm(*(z.denominator for z in x.values()));yden=lcm(*(z.denominator for z in y.values()))
    xi={j:int(z*xden) for j,z in x.items() if z};yi={j:int(z*yden) for j,z in y.items() if z}
    if any(z<0 for z in xi.values()):return False
    rhs=[0]*len(b);ix=a.indices;ptr=a.indptr
    for j,z in xi.items():
        for i in ix[ptr[j]:ptr[j+1]]:rhs[i]+=z
    if any(z!=int(t)*xden for z,t in zip(rhs,b)):return False
    if sum(yi.get(i,0)*int(v) for i,v in enumerate(b))*xden!=xi.get(0,0)*yden:return False
    if sum(map(abs,yi.values()))<2**61 and yden<2**61:
        yv=np.zeros(len(b),dtype='i8')
        for j,z in yi.items():yv[j]=z
        vals=a.T@yv;return vals[0]<=yden and np.max(vals[1:])<=0
    return all(sum(yi.get(i,0) for i in ix[ptr[j]:ptr[j+1]])<=(yden if j==0 else 0) for j in range(a.shape[1]))

def solve(n,w,kind,param, timelimit=120, limits=None, method="highs"):
    a,b,rr,keys,nbase=matrix(n,w,kind,param,limits)
    c=np.zeros(len(keys));c[0]=1
    r=linprog(c,A_eq=a,b_eq=b,bounds=(0,None),method=method,options={'time_limit':timelimit,'threads':1})
    rec={'N':n,'W':w,'universe':kind,'parameter':param,'positive_rows':len(b),'columns_after_implications':len(keys),'target_label_queries':0}
    if not r.success:
        rec['status']='UNRESOLVED';rec['solver_status']=int(r.status);return rec,None
    for den in [64,4096,1_000_000]:
        x=rational_vector(r.x,den);y=rational_vector(r.eqlin.marginals,den)
        if exact_check(a,b,x,y):
            rec.update(status='EXACT',minimum=str(x.get(0,Fraction(0))))
            save=lambda a,m: {str(int(a[j])):str(z) for j,z in m.items() if z}
            return rec,{'x':save(keys,x),'y':save(rr,y)}
    x=exact_active(a,b,r.x)
    if x is not None:
        for den in [64,4096,1000000]:
            y=rational_vector(r.eqlin.marginals,den)
            if exact_check(a,b,x,y):
                rec.update(status='EXACT',minimum=str(x.get(0,Fraction(0))))
                save=lambda a,m: {str(int(a[j])):str(z) for j,z in m.items() if z}
                return rec,{'x':save(keys,x),'y':save(rr,y)}
    if x is not None:
        yy=np.asarray(r.eqlin.marginals)
        near=np.flatnonzero(abs(np.asarray(a.T@yy)-c)<1e-9)
        v=exact_signed_active(a[:,near].T,np.asarray(c[near],dtype=int),yy)
        if v is not None and exact_check(a,b,x,v):
            rec.update(status='EXACT',minimum=str(x.get(0,Fraction(0))))
            save=lambda a,m: {str(int(a[j])):str(z) for j,z in m.items() if z}
            return rec,{'x':save(keys,x),'y':save(rr,v)}
    rec['status']='UNRESOLVED_RATIONAL_RECONSTRUCTION'
    return rec,None

def validate(n,w,kind,param,cert):
    a,b,rr,keys,_=matrix(n,w,kind,param)
    def remap(keys,vals):
        bykey={int(k):i for i,k in enumerate(keys)}
        return {bykey[int(k)]:Fraction(v) for k,v in vals.items()}
    return exact_check(a,b,remap(keys,cert['x']),remap(rr,cert['y']))

def exact_sparse(a,b,timelimit=30,guess=None):
    src=BASE/'exact_solve.cpp'
    exe=Path(tempfile.gettempdir())/('saito_v17_gmp_'+hashlib.sha256(src.read_bytes()).hexdigest()[:16])
    if not exe.exists():
        tmp=exe.with_suffix('.'+str(os.getpid()))
        subprocess.run(['g++','-O3','-std=c++17',str(src),'-lgmpxx','-lgmp','-o',str(tmp)],check=True)
        os.replace(tmp,exe)
    a=a.tocsr();lines=[f'{a.shape[0]} {a.shape[1]}']
    for i,z in enumerate(b):
        cols=a.indices[a.indptr[i]:a.indptr[i+1]]
        lines.append(f'{len(cols)} {z} '+' '.join(map(str,cols)))
    lines.append(' '.join(map(str,guess if guess is not None else [0]*a.shape[1])))
    try:
        r=subprocess.run([str(exe)],input='\n'.join(lines),encoding='ascii',capture_output=True,timeout=timelimit)
    except subprocess.TimeoutExpired:return None
    if r.returncode:return None
    return list(map(Fraction,r.stdout.splitlines()))

def exact_signed_active(a,b,v):
    return exact_active(a.tocsc(),b,v,signed=True)

def exact_active(a,b,v,signed=False):
    # A binary64 proposal only selects support. Try fixing small, well-separated
    # rational coordinates first; discard the entire candidate on any discrepancy.
    small={};rest=[]
    for j in np.flatnonzero(abs(v)>1e-9 if signed else v>1e-9):
        z=Fraction(float(v[j])).limit_denominator(32)
        if abs(float(z)-v[j])<1e-12:small[j]=z
        else:rest.append(j)
    rhs=list(map(Fraction,map(int,b)))
    for j,z in small.items():
        for i in a.indices[a.indptr[j]:a.indptr[j+1]]:rhs[i]-=z
    sol=exact_sparse(a[:,rest],rhs,guess=[Fraction(float(v[j])).limit_denominator(1<<26) for j in rest])
    if sol is None:return None
    small.update(zip(rest,sol))
    return small

if __name__=='__main__':
    import time
    n,w,kind,p=sys.argv[1:5];t=time.monotonic()
    r,s=solve(int(n),int(w),kind,int(p),int(sys.argv[5]) if len(sys.argv)>5 else 120)
    print(r,'seconds',round(time.monotonic()-t,2),flush=True)
    if s is not None:
        dest=BASE/'witnesses';dest.mkdir(exist_ok=True)
        (dest/f'{n}_{w}_{kind}_{p}.json').write_text(json.dumps({'receipt':r,**s},separators=(',',':'))+'\n')

