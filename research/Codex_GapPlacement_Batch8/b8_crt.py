"""Directed conditional CRT energy on full factorial phase grids."""
from fractions import Fraction
from math import prod

import numpy as np

from b8_common import array, i64, native
from b8_exact_log import ceiling, Q, LN2

CQ=1<<80


def pq(n,d):
    return str(Fraction(n,d)) if d else None


def contract(a,p,primes):
    ll=native('b8_t2_moment').conditional_pair_moment
    I,U,W=[array(x) for x in (np.int64,np.uint32,np.uint64)]
    ll.argtypes=[I,i64,i64,U,i64,W]
    ll.restype=i64
    mem=np.empty((3+2*p,2),np.uint64)
    status=ll(a,len(a),p,primes,len(primes),mem)
    assert status==0,status
    vals=[int(x)|(int(y)<<64) for x,y in mem]
    D=(vals[0],vals[1]);G=list(zip(vals[3::2],vals[4::2]))
    return D,G,vals[2]


def square_interval(a,b):
    return [0 if a<=0<=b else min(a*a,b*b),max(a*a,b*b)]


def phase_energy(F,A,B,e,p,c):
    d=p*CQ
    J=len(e)
    weights=[]
    for x,y in zip(A,B):
        lo=max(0,y[0]-2*c*x[1]+CQ*c*c,square_interval(x[0]-c*CQ,x[1]-c*CQ)[0]//CQ)
        hi=y[1]-2*c*x[0]+CQ*c*c
        assert lo<=hi
        weights.append((lo,hi))
    counts=np.bincount(e%p,minlength=p).tolist()
    main=[J*sum(x[j] for x in weights) for j in (0,1)]
    obs=[p*sum(k*x[j] for k,x in zip(counts,weights)) for j in (0,1)]
    clipped=sum((int(x)-c)**2 for x in F)
    arc=[0,0]
    for i in range(p):
        b=p*counts[i]-J
        for j in (0,1):arc[j]+=b*weights[i][j if b>=0 else 1-j]
    cap=J%p*(p-J%p)*(max(x[1] for x in weights)-min(x[0] for x in weights))
    arc=[max(arc[0],-cap),min(arc[1],cap)]
    assert arc[0]<=arc[1]
    tail=[clipped*d-obs[1],clipped*d-obs[0]]
    absolute=[max(0,tail[0],-tail[1]),max(abs(x) for x in tail)]
    rel=[pq(absolute[0],main[1]),pq(absolute[1],main[0])] if main[0]>0 else None
    return {'center':c,'den':d,'main':main,'arc':arc,'pincer_cap':cap,'signed_tail':tail,
            'abs_tail_over_main':rel,'early_center_energy':clipped}



def centers(F):
    n=len(F)
    s=sum(map(int,F))
    l=s*Q//((Q+LN2[1])*n);h=s*Q//((Q+LN2[0])*n)
    assert l==h
    return l


def tensor(base,bank,dims,p,q=None):
    layout=(*dims,p) if q is None else (*dims,p,q)
    data=base if q is None else base*q+bank%q
    h=np.bincount(data,minlength=prod(layout)).reshape(layout)
    for i in range(len(dims)):
        h=h.sum(axis=i,keepdims=True)-h
    return h


def phases(bank,z,source,h,q_exact=47):
    primes=(3,5,7) if h==420 else (3,5,7,11)
    p=11 if h==420 else 13
    q=[int(v) for v in source if v<=z and v not in (2,*primes,p)]
    data=bank*0
    for k in primes:
        data=data*k+bank%k
    base=data*p+bank%p
    hist=tensor(base,bank,primes,p)
    n=hist.sum(axis=-1,keepdims=True)-hist
    sL=np.zeros_like(n);sH=np.zeros_like(n)
    scale=1<<22
    L=H=CQ;l=u=CQ
    cap=CQ
    span=int(bank[-1]-bank[0])
    used=1
    for a in q:
        L=L*(a-1)//a;H=ceiling(H*(a-1),a)
        l=l*(a-2)//a;u=ceiling(u*(a-2),a)
        if used*a<=span:
            cap=ceiling(cap*(a-1),a-2)
            used*=a
        if a<=q_exact:
            hh=tensor(base,bank,primes,p,a)
            v=hh.sum(axis=-2,keepdims=True)-hh
            b=(v*v).sum(axis=-1)-n
            assert (b>=0).all()
            sL+=b*scale//(a-2)
            sH+=(b*scale+a-3)//(a-2)
        elif a<=span//2:
            # The physical native bank lies on the odd lattice.
            b=n*np.minimum(n-1,span//(2*a))
            sH+=(b*scale+a-3)//(a-2)
    return p,primes,(L,H),(l,u),cap,n,sL,sH,scale,q


def bounded(data,e):
    p,locked,D,D2,cap,n,lo,hi,K,q=data
    inds=tuple(e%a for a in locked)
    m=[int(x) for x in n[inds]]
    A=[];B=[]
    for M,l,h in zip(m,lo[inds],hi[inds]):
        l,h=int(l),int(h)
        S=M*(M-1)
        P0=D2[0]*(S*K+l)//K
        S_hi=ceiling(h*(CQ+cap),2*CQ)
        P1=ceiling(D2[1]*(S*K+S_hi),K)
        A.append((M*D[0],M*D[1]))
        B.append((M*D[0]+P0,M*D[1]+P1))
    return A,B


def exact(data,e,bank):
    p,lock,*other=data
    a=bank
    for q in lock:
        a=a[(e-a)%q!=0]
    q=np.asarray(data[-1],np.uint32)
    D,G,err=contract(a,p,q)
    h=np.bincount(a%p,minlength=p)
    A=[(int(len(a)-m)*D[0],int(len(a)-m)*D[1]) for m in h]
    B=bounded(data,e)[1]
    assert all(max(l,x)<=min(u,y) for (l,u),(x,y) in zip(B,G))
    return A,G,err


def legacy_center(A,p):
    lo=(2*sum(x[0] for x in A)+p*CQ)//(2*p*CQ)
    hi=(2*sum(x[1] for x in A)+p*CQ)//(2*p*CQ)
    assert lo==hi
    return lo
