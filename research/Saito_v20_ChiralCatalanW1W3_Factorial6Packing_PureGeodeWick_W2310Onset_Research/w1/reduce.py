"""Triangular integer change of equality coordinates by divisor inversion."""
import numpy as np
from scipy import sparse
from math import gcd
def mobius(eq,n,w):
    Q=2*n
    mu=[1]*(Q+1);prime=[True]*(Q+1)
    for p in range(2,Q+1):
        if prime[p]:
            for k in range(p,Q+1,p):mu[k]*=-1;prime[k]=False
            for k in range(p*p,Q+1,p*p):mu[k]=0
    sub={}
    for i,(d,m,r) in enumerate(eq):
        # Equalities are stored only at maximal resolutions for this d.
        by=sub.setdefault(int(d),{});by.setdefault(int(m),[]).append((int(r),i))
    starts=[0];ids=[];vals=[]
    for i,(d,m,r) in enumerate(eq.tolist()):
        ids.append(i);vals.append(1)
        for f in range(2,Q//d//max(m,1)+1):
            if not mu[f] or d*f not in sub:continue
            by=sub[d*f]
            for M in by:
                if M==m or (M>0 and (m==0 or M%m==0)):
                    for R,j in by[M]:
                        if m==0 or R%m==r:ids.append(j);vals.append(mu[f])
                    break
        starts.append(len(ids))
    return sparse.csr_matrix((np.array(vals,'i4'),np.array(ids,'i4'),np.array(starts,'i4')),(len(eq),len(eq)))
