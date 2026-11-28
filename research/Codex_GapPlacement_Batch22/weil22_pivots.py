"""Integer lower pivot bounds for a Toeplitz pencil after triangular congruence."""
from fractions import Fraction
from math import ceil
import gmpy2 as gp
import numpy as np
import scipy.linalg as la

UNIT=10**19
GRID=10**26
PREC=2**48

def lower_pivots(c):
    """A floating prediction filter is a proposal. All inequalities below are integer."""
    n=len(c)
    if c[0]<=0:
        return 0
    a=np.array([np.longdouble(str(x))/np.longdouble(str(c[0])) for x in c])
    v=a[0]
    coeff=np.empty(0,dtype=np.longdouble)
    filters=[[PREC]]
    for i in range(1,n):
        gain=-(a[i]+np.dot(coeff,a[i-1:0:-1]))/v
        if abs(gain)>=1:
            return 0
        coeff=np.append(coeff+gain*coeff[::-1],gain)
        v*=1-gain*gain
        filters.append([int(np.rint(x*PREC)) for x in coeff[::-1]]+[PREC])
    weights=[sum(map(abs,row)) for row in filters]
    # Every true convolution coefficient fits strictly inside half a digit.
    bits=(2*max(map(abs,c))*max(weights)).bit_length()+1
    base=gp.mpz(1)<<bits
    def ones(k):
        return ((gp.mpz(1)<<(bits*k))-1)//(base-1)
    def pack_signed(seq):
        offset=max(0,-min(seq))
        return gp.pack([x+offset for x in seq],bits)-offset*ones(len(seq))
    packed=pack_signed(c[:0:-1]+c)
    diag=[];err=[]
    for i, row in enumerate(filters):
        shifted=packed*pack_signed(row)+(base//2)*ones(2*n+i)
        assert shifted>=0
        segment=(shifted >> (bits*(n-1))) & ((gp.mpz(1)<<(bits*(i+1)))-1)
        vals=list(map(int,gp.unpack(segment,bits)))
        vals.extend([0]*(i+1-len(vals)))
        vals=[x-int(base//2) for x in vals]
        if i in (0,n//2,n-1):
            for j in (0,i//2,i):
                assert vals[j]==sum(row[k]*c[abs(k-j)] for k in range(i+1))
        e=max((abs(x) for x in vals[:-1]),default=0)
        diag.append(PREC*vals[-1]-e*(weights[i]-PREC))
        err.append(e)
    # On i>j, |(A T A^t)_ij| <= err[i] * ||A_j||_1.
    tail=sum(err);prefix=0;low=None
    for i in range(n):
        tail-=err[i]
        bound=diag[i]-prefix*err[i]-weights[i]*tail
        low=bound if low is None else min(low,bound)
        prefix+=weights[i]
    return max(0,low)


def eigencert(A,B):
    """Bounds are integer numerators / UNIT. A and B have common column scale GRID."""
    n=len(A); ix=np.abs(np.subtract.outer(np.arange(n),np.arange(n)))
    def center(bands):
        v=[(a+b)//2 for a,b in bands]
        r=[max(x-a,b-x) for (a,b),x in zip(bands,v)]
        return v,r
    a,e=center(A); b,f=center(B)
    V=np.array(a,float)[ix]/float(GRID); G=np.array(b,float)[ix]/float(GRID)
    ev,vec=la.eigh(V,G,subset_by_index=[0,0],driver='gvx')
    y=vec[:,0]/max(abs(vec[:,0])); y=[round(float(t)*2**44) for t in y]
    corr=[(1 if j==0 else 2)*sum(x*z for x,z in zip(y,y[j:])) for j in range(n)]
    def ray(col,r):
        x=sum(v*z for v,z in zip(col,corr));eps=sum(v*abs(z) for v,z in zip(r,corr))
        return x-eps,x+eps
    bot=ray(b,f);top=ray(a,e)[1]
    assert bot[0]>0
    hi=ceil(UNIT*max(Fraction(top,bot[0]),Fraction(top,bot[1])))
    guess=min(hi,round(ev[0]*UNIT))
    delta=max(10,abs(hi-guess)*2,abs(guess)//200)
    for _ in range(80):
        lo=guess-delta
        er=[x*UNIT+abs(lo)*z for x,z in zip(e,f)]
        cum=[0]
        for x in er[1:]:
            cum.append(cum[-1]+x)
        c=[x*UNIT-lo*z for x,z in zip(a,b)]
        c[0]-=er[0]+max(cum[i]+cum[n-1-i] for i in range(n))
        pivot=lower_pivots(c)
        if pivot>0:
            return dict(band=[int(lo),int(hi)],min_pivot_numerator=int(pivot))
        delta*=2
    raise ArithmeticError("Failed to certify a lower pivot")


def inverse_sobolev(n,s,diag):
    """Exact inverse-Sobolev symbol coefficients at rho=1/4 with D00=G00."""
    from math import comb,floor
    def numerator(j):
        v=[comb(s+k-1,s-1)*comb(s+k+j-1,s-1) for k in range(2*s-1)]
        total=Fraction(0)
        for k in range(2*s-1):
            total+=v[0]*Fraction(16,15**(k+1))
            v=[y-x for x,y in zip(v,v[1:])]
        return total
    d0=numerator(0)
    out=[]
    for j in range(n):
        x=numerator(j)/(d0*4**j)
        out.append([floor(x*diag[0]),ceil(x*diag[1])])
    assert out[0]==diag
    return out
