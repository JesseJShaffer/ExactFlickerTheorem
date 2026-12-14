"""Exact Möbius row changes expose and eliminate the unit columns indexed by small heads."""
from scipy.sparse import csr_matrix
import tempfile,subprocess,numpy as np
from pathlib import Path
from fractions import Fraction as F
from functools import cache
from hashlib import sha256
from math import isqrt
HERE=Path(__file__).resolve().parent
@cache
def triangular(q):
    mu=np.ones(q+1,dtype=np.int16);mark=np.zeros(q+1,dtype='?')
    for p in range(2,q+1):
        if mark[p]:continue
        mark[p::p]=True;mu[p::p]*=-1
        if p*p<=q:mu[p*p::p*p]=0
    v=[];ix=[];ptr=[0]
    for d in range(1,q+1):
        for k in range(1,q//d+1):
            if mu[k]:ix.append(k*d-1);v.append(mu[k])
        ptr.append(len(ix))
    return csr_matrix((np.array(v,dtype='int32'),ix,ptr),shape=(q,q))
@cache
def executable():
    source=HERE/'coefficients.cpp'
    dest=Path(tempfile.gettempdir())/('saito_signed_vars_'+sha256(source.read_bytes()).hexdigest()[:16])
    if not dest.exists():
        with tempfile.TemporaryDirectory() as t:
            exe=Path(t)/'signed'
            subprocess.run(['g++','-O3','-std=c++17',str(source),'-lgmp','-lgmpxx','-o',str(exe)],check=True)
            exe.replace(dest)
    return str(dest)
def solve(a,rhs):
    a=a.tocsr();m,n=a.shape
    lines=[f'{m} {n}']
    for i,v in enumerate(rhs):
        l,h=a.indptr[i:i+2];lines.append(f'{h-l} {v} '+' '.join(f'{int(j)} {int(c)}'for j,c in zip(a.indices[l:h],a.data[l:h])))
    lines.append('0 '*n)
    data=subprocess.check_output([executable()],input='\n'.join(lines),text=True)
    return list(map(F,data.splitlines()))
def dot(a,x):
    a=a.tocsr();r=[]
    for i in range(a.shape[0]):
        l,h=a.indptr[i:i+2];r.append(sum((int(c)*x[j]for c,j in zip(a.data[l:h],a.indices[l:h])),0))
    return r
def reconstruct(A,rows,cols,ids,rhs,cost,n):
    # On the set of all supported head-smooth divisor rows, mu gives the
    # exact inverse of zeta. Dropping absent primes>N preserves every column.
    q=A.shape[0];V=triangular(q)[rows,:][:,rows].tocsr()
    B=(V@A[rows,:][:,cols].astype('int32')).tocsc();B.eliminate_zeros()
    b=V@rhs[rows];sub=[j for j,c in enumerate(cols) if ids[c]<=n]
    rid={d+1:i for i,d in enumerate(rows)};srow=[rid[ids[cols[j]]]for j in sub]
    # Verify the exact structural identity separately from subsequent elimination.
    for j,r in zip(sub,srow):
        l,h=B.indptr[j:j+2];assert h==l+1 and B.indices[l]==r and B.data[l]==1
    rset=set(srow);cset=set(sub);ir=[i for i in range(len(rows)) if i not in rset]
    ic=[j for j in range(len(cols)) if j not in cset]
    H=B[srow,:][:,ic].tocsr();E=B[ir,:][:,ic].tocsr()
    X=solve(E,b[ir]);sx=[int(v)-w for v,w in zip(b[srow],dot(H,X))]
    x=[F(0)]*len(cols)
    for ix,v in zip(sub,sx):x[ix]=v
    for ix,v in zip(ic,X):x[ix]=v
    sc=[cost[cols[j]]for j in sub]
    dr=[cost[cols[j]]-v for j,v in zip(ic,dot(H.T,sc))]
    dr=solve(E.T,dr);yp=[F(0)]*len(rows)
    for r,v in zip(srow,sc):yp[r]=v
    for r,v in zip(ir,dr):yp[r]=v
    y=dot(V.T,yp)
    return x,y
