"""Optional rapid proposal of exact primal and directed dual vectors on an existing full basis.

UMFPACK proposes binary digits. Every accepted nonnegative primal satisfies each
original moment as an integer equality. Global log-cost repricing in tight.py
certifies dual feasibility. The shipped replay can use the rational vectors alone.
"""
import argparse
import ctypes as C
from fractions import Fraction as F
from math import factorial,gcd,lcm
from pathlib import Path
import zlib
import numpy as np



BASE=1<<20

class NumericLU:
    def __init__(self,A):
        self.matrix=A.astype(float).tocsc()
        self.matrix.sort_indices()
        self.ptr=self.matrix.indptr.astype('int32')
        self.ind=self.matrix.indices.astype('int32')
        self.val=self.matrix.data.astype(float)
        self.lib=C.CDLL('libumfpack.so.6')
        self.symbolic=C.c_void_p();self.numeric=C.c_void_p()
        self.args=tuple(C.c_void_p(v.ctypes.data)for v in (self.ptr,self.ind,self.val))
        self.control=(C.c_double*20)();self.info=(C.c_double*90)()
        self.lib.umfpack_di_defaults(self.control)
        self.control[7]=0 # Exact integer residual updates are performed outside the LU.
        n=A.shape[0]
        assert self.lib.umfpack_di_symbolic(n,n,*self.args,C.byref(self.symbolic),self.control,self.info)==0
        assert self.lib.umfpack_di_numeric(*self.args,self.symbolic,C.byref(self.numeric),self.control,self.info)==0
        self.lib.umfpack_di_free_symbolic(C.byref(self.symbolic))
    def solve(self,r):
        b=r.astype(float);x=np.empty(b.shape)
        status=self.lib.umfpack_di_solve(0,*self.args,C.c_void_p(x.ctypes.data),C.c_void_p(b.ctypes.data),self.numeric,self.control,self.info)
        if status or not np.isfinite(x).all():raise ArithmeticError('unstable proposal')
        return x
    def close(self):self.lib.umfpack_di_free_numeric(C.byref(self.numeric))

class Digits:
    def __init__(self,E):
        self.E=E.astype('int64').tocsr();self.lu=NumericLU(self.E)
        self.degree=int(np.max(np.asarray(abs(self.E).sum(axis=1))))
    def correction(self,r):
        proposal=self.lu.solve(r)
        if np.max(np.abs(proposal))>=1<<47:raise ArithmeticError('digit too large')
        z=np.rint(proposal).astype('int64')
        if self.degree*int(np.max(abs(z)))>=1<<60:raise ArithmeticError('dot product overflow')
        after=r-self.E@z
        if int(np.max(abs(after)))*BASE>=1<<60:raise ArithmeticError('residual overflow')
        return z,after

def lift_primal(E,rhs):
    solver=Digits(E);z,r=solver.correction(rhs)
    words=list(map(int,z));den=1;rng=np.random.default_rng(1517)
    samples=[rng.choice(len(words),size=min(k,len(words)),replace=False).tolist()for k in (17,23,28,31,41,53,59,68)]
    for stage in range(1,601):
        den*=BASE;z,r=solver.correction(r*BASE)
        words=[a*BASE+int(b)for a,b in zip(words,z)]
        if stage%8:continue
        q=1;limit=1<<(stage*10-34)
        for subset in samples:
            guess=F(sum(words[j]for j in subset),den).limit_denominator(limit)
            q=lcm(q,guess.denominator)
            if q.bit_length()>stage*20-35:break
        if q.bit_length()>stage*20-210:continue
        # Clear possible small common factors lost by the chosen linear projections.
        q*=factorial(32)
        x=[(q*v+den//2)//den for v in words]
        if min(x)>=0 and all(v==q*int(t)for v,t in zip(dot(E,x),rhs)):
            solver.lu.close();return q,x
    solver.lu.close()
    raise ArithmeticError('no exact primal recovered')

def lift_dual(E,rhs):
    solver=Digits(E);m=E.shape[1];words=[0]*m;res=np.zeros(m,dtype='int64')
    top=(max(abs(u).bit_length()for u in rhs)+19)//20
    for j in range(top,-1,-1):
        part=[w>>(20*j)for w in rhs] if j==top else [(w>>(20*j))%BASE for w in rhs]
        z,res=solver.correction(res*BASE+np.array(part,dtype='int64'))
        words=[w*BASE+int(t) for w,t in zip(words,z)]
    solver.lu.close();return words


def dot(A,x):
    a=A.tocsr();ix=a.indices.tolist();st=a.indptr.tolist()
    return [sum(x[j]for j in ix[st[i]:st[i+1]]) for i in range(a.shape[0])]
